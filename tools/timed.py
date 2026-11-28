# timed.py <cmd...>: run a command, then print wall time and the peak RSS of its largest descendant.
import resource, subprocess, sys, time
t = time.time()
rc = subprocess.call(sys.argv[1:])
ru = resource.getrusage(resource.RUSAGE_CHILDREN)
print("TIME wall=%.0fs maxrss=%.2fGB exit=%d" % (time.time() - t, ru.ru_maxrss / 1048576, rc))
sys.exit(rc)
