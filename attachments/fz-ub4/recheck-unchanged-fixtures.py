from pathlib import Path
import concurrent.futures, json, os, re, signal, subprocess, tempfile

root = Path(os.environ['FZ_FIXTURE_AUDIT_DIR']).resolve()
base = Path.cwd()
inputs = [json.loads(line) for line in (root/'unchanged-source-inputs.jsonl').read_text().splitlines()]
assert len(inputs) == 884
records = root/'original-recheck'
records.mkdir(exist_ok=True)
fz = base/'target/debug/fz2'
def run(command, cwd):
    with subprocess.Popen(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True) as child:
        try:
            stdout, stderr = child.communicate(timeout=25)
            timed_out = False
        except subprocess.TimeoutExpired:
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            stdout, stderr = child.communicate()
            timed_out = True
    return dict(status=child.returncode, stdout=stdout.decode(errors='replace'), stderr=stderr.decode(errors='replace'), timed_out=timed_out)

def observe(row):
    path = base/'fixtures'/(row['name']+'.fz')
    assert path.is_file()
    with tempfile.TemporaryDirectory() as cwd:
        elixir = run(['elixir','--erl','-logger level none',path,*row['args']],cwd)
    stdout = elixir['stdout']
    stderr = elixir['stderr']
    inapplicable = (
        re.search(r'\bcannot invoke (?:def|defp|defmacro|@)/\d outside module',stderr)
        or re.search(r'^\s*extern\s',path.read_text(),flags=re.M)
        or re.search(r'^\s*# count:',path.read_text(),flags=re.M)
        or row['kind']=='test'
    )
    lanes = {}
    # Elixir exit 0 and a phase-appropriate Elixir refusal are both evidence.
    # Save the Fz result on all lanes for each original that gets past incidental syntax.
    if not inapplicable:
        for lane in row['paths']:
            with tempfile.TemporaryDirectory() as cwd:
                if lane == 'build':
                    image = Path(cwd)/'program'
                    compile = run([fz,'build',path,'-o',image],cwd)
                    if compile['status'] != 0:
                        lanes[lane] = dict(phase='build', **compile)
                        continue
                    lanes[lane] = dict(phase='run',**run([image,*row['args']],cwd))
                else:
                    lanes[lane] = run([fz,lane,path,*row['args']],cwd)
    (records/(path.stem+'.json')).write_text(json.dumps(dict(name=row['name'],expect=row['expect'],elixir=elixir,fz=lanes)))

with concurrent.futures.ThreadPoolExecutor(max_workers=10) as pool:
    list(pool.map(observe,inputs))
print(f'{len(inputs)} original Elixir invocations recorded')
