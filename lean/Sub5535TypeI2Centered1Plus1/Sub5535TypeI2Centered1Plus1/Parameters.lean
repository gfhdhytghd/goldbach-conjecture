namespace AN3Data
def numerator : Nat := 33182
def denominator : Nat := 60000
def mesh : Nat := 75
end AN3Data

namespace AN3Sieve.Grid
def scale : Nat := AN3Data.denominator
def window : Nat := AN3Data.numerator
def z : Nat := 6362
def gammaStart : Nat := 11220
def gammaEnd : Nat := 15120
def recoveryThreshold : Nat := 2500000
end AN3Sieve.Grid
