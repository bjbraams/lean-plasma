#!/usr/bin/env bash
# lean-plasma roadmaps, filing 1: push dlmf and one PR branch to origin, then open the PR upstream.
#
#   1. Replace the '...' below by your GitHub write token (or export GITHUB_WRITE_TOKEN and leave it).
#   2. bash ~/lean-plasma/Roadmaps/filing1/push-and-open.sh            (dry run: shows what it would do)
#      bash ~/lean-plasma/Roadmaps/filing1/push-and-open.sh --post     (pushes and opens the PRs)
#
# Rerunning is safe: branches already on origin are pushed again (no-op), and PRs that already
# exist for a branch are skipped. PR titles and bodies are read from each draft's body.md
# (line 1 = title). The token is sent only in the Authorization header to api.github.com and is
# never printed.
set -euo pipefail
: "${GITHUB_WRITE_TOKEN:=...}"
export GITHUB_WRITE_TOKEN
[[ $GITHUB_WRITE_TOKEN == ... ]] && { echo "Fill in GITHUB_WRITE_TOKEN in this script first."; exit 1; }

cd /ufs/braams/TauCetiRoadmap
BRANCHES=(hermite-expansions-polar-coordinates)
for b in "${BRANCHES[@]}"; do
  git show-ref -q --verify "refs/heads/$b" || { echo "missing local branch $b (run publish.sh first)"; exit 1; }
done

if [[ ${1:-} == --post ]]; then
  git push origin dlmf "${BRANCHES[@]}"
  sleep 30
else
  echo "(dry run) would run: git push origin dlmf ${BRANCHES[*]}"
fi

python3 -I - "${1:-}" <<'PY'
import json, os, subprocess, sys, urllib.error, urllib.request
API = 'https://api.github.com/repos/TauCetiProject/TauCetiRoadmap'
TOK = os.environ['GITHUB_WRITE_TOKEN']
PRS = [('hermite-expansions-polar-coordinates',
        '/ufs/braams/lean-plasma/Roadmaps/HermiteExpansionsInPolarCoordinates')]
post = sys.argv[1:] == ['--post']

def call(method, url, data=None):
    req = urllib.request.Request(url, method=method,
                                 data=None if data is None else json.dumps(data).encode(),
                                 headers={'Authorization': 'Bearer ' + TOK,
                                          'Accept': 'application/vnd.github+json',
                                          'Content-Type': 'application/json'})
    try:
        with urllib.request.urlopen(req) as r:
            return json.load(r)
    except urllib.error.HTTPError as e:
        try: msg = json.load(e)
        except Exception: msg = ''
        sys.exit(f'{method} {url}: HTTP {e.code} {msg}; stopped, rerun is safe')

url = subprocess.run(['git', '-C', '/ufs/braams/TauCetiRoadmap', 'remote', 'get-url', 'origin'],
                     capture_output=True, text=True).stdout.strip()
owner = url.rstrip('/').removesuffix('.git').replace(':', '/').split('/')[-2]
for branch, draft in PRS:
    name = draft.rsplit('/', 1)[1]
    title, body = open(f'{draft}/body.md').read().split('\n', 1)
    existing = call('GET', f'{API}/pulls?state=all&head={owner}:{branch}')
    if existing:
        print(f'{name}: PR #{existing[0]["number"]} already exists ({existing[0]["state"]})')
        continue
    print(f'{name}: {"OPEN" if post else "would open"} {owner}:{branch} -> main, title {title.strip()!r}')
    if post:
        pr = call('POST', f'{API}/pulls', {'title': title.strip(), 'body': body.strip() + '\n',
                                           'head': f'{owner}:{branch}', 'base': 'main'})
        print(f'   opened #{pr["number"]}: {pr["html_url"]}')
PY
