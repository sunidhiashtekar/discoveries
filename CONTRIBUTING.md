# Updating a record

Add the claim and its scope to `data/records.json`. Use the original author list for a paper and give the DOI. For a formal result, identify the statement, Lean file, source revision, and the checker or reproduction instructions available for that revision. Describe finite bounds and unresolved cases explicitly.

Record a public submission in `data/submissions.json` with its upstream decision. A successful local check, a community review, and a merged pull request are different events. When the decision changes, update its date, status, and evidence together.

Place reproducible project bundles in `solves/` and supporting evidence in `evidence/`. Keep any original authorship or license notices with the files. Add the SHA-256 of each evidence file to `data/artifacts.sha256`. Rebuild the catalog and run the integrity checks from the repository root.

```sh
python3 scripts/catalog.py
python3 scripts/verify.py
```

To refresh the portfolio, set the review date in `upstream.json` and run `python3 scripts/catalog.py --site-data /path/to/portfolio/research-catalog.json`. Build the portfolio with `node build.mjs` and verify the published pages after deployment.
