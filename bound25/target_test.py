"""Aim the model test at one planted structure until a wanted system is exercised."""
import json, random, sys
import model_test as mt

def main(seed, want, tries, dest):
    recipe = dict(blocks=['d4']*4, six=())
    rng = random.Random(7919*seed+13)
    with open(dest, 'a') as f:
        def log(row):
            f.write(json.dumps(row)+'\n'); f.flush()
        for _ in range(tries):
            rows = []
            try:
                mt.test_code(mt.complete(mt.plant(recipe, rng), rng), [0], rows.append)
            except mt.Skip as e:
                log(dict(skip=str(e), recipe=recipe)); continue
            for r in rows:
                log(r)
            log(dict(done=recipe))
            if any(r['plan'] == want for r in rows):
                return

if __name__ == '__main__':
    main(int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
