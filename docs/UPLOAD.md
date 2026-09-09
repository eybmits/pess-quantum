# Uploading the prepared repository

The intended GitHub destination is `eybmits/pess-quantum`, initially private.
The prepared files do not imply that this remote repository already exists.
The connected GitHub tools can upload content and commits but do not expose
repository creation in the authoring session.

Create the empty repository under your account using [GitHub's new-repository
page](https://github.com/new): choose owner **eybmits**, name **pess-quantum**,
visibility **Private**, and leave README, license and gitignore initialization
off. The prepared repository already supplies its own README and gitignore.
Then give the repository URL to the assistant so the prepared files can be
uploaded through the existing GitHub connection.

Alternatively, the `.bundle` delivery preserves the prepared local commit.
After creating the empty GitHub repository, restore and push it with your
normal GitHub Git authentication:

```sh
git clone pess-quantum.bundle pess-quantum
cd pess-quantum
git remote set-url origin https://github.com/eybmits/pess-quantum.git
git push -u origin main
```

The source ZIP contains the same tracked research files for inspection. No
public license, DOI, GitHub release or successful hosted CI result is claimed.
The workflow is manually triggered after upload; see
[REPRODUCIBILITY.md](REPRODUCIBILITY.md).
