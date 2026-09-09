/* Lean embedding driver. Uses the unmodified distributed frontend and kernel,
   with explicit search-path configuration instead of executable discovery.
   Usage: frontend-driver source.lean Module.Name [output.olean] */
#include <lean/lean.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern void lean_initialize_runtime_module(void);
extern void lean_initialize(void);
extern void lean_io_mark_end_initialization(void);
extern lean_object *initialize_Lean(uint8_t, lean_object *);
extern lean_object *l_Lean_initSearchPath(lean_object *, lean_object *, lean_object *);
extern lean_object *lean_enable_initializer_execution(lean_object *);
extern lean_object *lean_run_frontend(lean_object *, lean_object *, lean_object *,
    lean_object *, uint32_t, lean_object *, uint8_t, lean_object *, lean_object *, lean_object *);
extern lean_object *lean_write_module(lean_object *, lean_object *, lean_object *);
extern lean_object *lean_name_mk_string(lean_object *, lean_object *);
extern lean_object *l_Lean_Name_mkStr1(lean_object *);
extern lean_object *l_Lean_Options_empty;
static void check(lean_object *r) {
    if (lean_io_result_is_error(r)) { lean_io_result_show_error(r); exit(2); }
}
int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: frontend-driver file module [olean]\n"); return 2; }
    const char *root = getenv("LEAN_SYSROOT");
    if (!root) { fprintf(stderr, "LEAN_SYSROOT is required\n"); return 2; }
    FILE *f = fopen(argv[1], "rb");
    if (!f) { perror(argv[1]); return 2; }
    fseek(f, 0, SEEK_END); long size = ftell(f); rewind(f);
    char *input = malloc(size + 1);
    if (fread(input, 1, size, f) != (size_t)size) return 2;
    input[size] = 0; fclose(f);
    lean_initialize_runtime_module();
    lean_initialize();
    lean_object *r = initialize_Lean(1, lean_io_mk_world()); check(r); lean_dec(r);
    lean_io_mark_end_initialization();
    lean_init_task_manager_using(2);
    r = lean_enable_initializer_execution(lean_io_mk_world()); check(r); lean_dec(r);
    r = l_Lean_initSearchPath(lean_mk_string(root), lean_box(0), lean_io_mk_world());
    check(r); lean_dec(r);
    lean_object *name = NULL;
    char *parts = strdup(argv[2]);
    for (char *p = strtok(parts, "."); p; p = strtok(NULL, "."))
        name = name ? lean_name_mk_string(name, lean_mk_string(p))
                    : l_Lean_Name_mkStr1(lean_mk_string(p));
    free(parts);
    lean_inc(l_Lean_Options_empty);
    r = lean_run_frontend(lean_mk_string(input), l_Lean_Options_empty,
        lean_mk_string(argv[1]), name, 0, lean_box(0), 0,
        lean_mk_empty_array(), lean_mk_empty_array(), lean_io_mk_world());
    check(r);
    lean_object *pair = lean_io_result_get_value(r);
    if (!lean_unbox(lean_ctor_get(pair, 1))) return 1;
    if (argc >= 4) {
        lean_object *env = lean_ctor_get(pair, 0); lean_inc(env);
        lean_object *w = lean_write_module(env, lean_mk_string(argv[3]), lean_io_mk_world());
        check(w); lean_dec(w);
    }
    return 0;
}
