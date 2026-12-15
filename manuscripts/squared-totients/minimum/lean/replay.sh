set -eu
lake build
lake env leanchecker Minimum
echo 'Kernel replay passed for Minimum'
lake env lean --stdin <<'LEAN'
module
import Minimum
#print SquaredTotient.Hit
#check SquaredTotient.witness
#check SquaredTotient.cofactor
#check SquaredTotient.strip
#check SquaredTotient.least_of_checks
#check SquaredTotient.refutes_bound
#print axioms SquaredTotient.totient_N
#print axioms SquaredTotient.totient_M
#print axioms SquaredTotient.witness
#print axioms SquaredTotient.cofactor
#print axioms SquaredTotient.strip
#print axioms SquaredTotient.least_of_checks
#print axioms SquaredTotient.refutes_bound
LEAN
