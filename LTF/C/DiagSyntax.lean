import LTF.C.TripleNaming
import LTF.C.DiagonalReading

/-! Two bounded formulas use one three-coordinate internal language. -/
namespace LTF.C.Hilbert.C2.DiagSyntax
open Formula EntryCanon
open AtomicClause (maps)
open LimitCodes (atomic no arrow every ag ng ig ug)
open DiagCodes (equal eg)
open Triple (pack)
set_option maxRecDepth 8192

def raw60 := equal 20 20 60
def guard60 := eg 20 20 60
def mean60 := eq 50 50

def raw61 := no 60 61
def guard61 := ng 60 61
def mean61 := neg mean60

def raw62 := atomic 20 23 62
def guard62 := ag 20 23 62
def mean62 := mem 50 52

def raw63 := arrow 62 61 63
def guard63 := ig 62 61 63
def mean63 := imp mean62 mean61

def raw64 := every 20 63 64
def guard64 := ug 20 63 64
def mean64 := all 50 mean63

def raw65 := no 64 65
def guard65 := ng 64 65
def mean65 := neg mean64

def raw66 := atomic 21 20 66
def guard66 := ag 21 20 66
def mean66 := mem 51 50

def raw67 := equal 23 21 67
def guard67 := eg 23 21 67
def mean67 := eq 52 51

def raw68 := atomic 23 20 68
def guard68 := ag 23 20 68
def mean68 := mem 52 50

def raw69 := arrow 68 67 69
def guard69 := ig 68 67 69
def mean69 := imp mean68 mean67

def raw70 := every 23 69 70
def guard70 := ug 23 69 70
def mean70 := all 52 mean69

def raw71 := no 70 71
def guard71 := ng 70 71
def mean71 := neg mean70

def raw72 := arrow 66 71 72
def guard72 := ig 66 71 72
def mean72 := imp mean66 mean71

def raw73 := no 72 73
def guard73 := ng 72 73
def mean73 := neg mean72

def raw74 := arrow 62 73 74
def guard74 := ig 62 73 74
def mean74 := imp mean62 mean73

def raw75 := every 20 74 75
def guard75 := ug 20 74 75
def mean75 := all 50 mean74

def raw76 := no 75 76
def guard76 := ng 75 76
def mean76 := neg mean75

def raw77 := arrow 65 76 77
def guard77 := ig 65 76 77
def mean77 := imp mean65 mean76

def raw78 := no 77 78
def guard78 := ng 77 78
def mean78 := neg mean77

def raw79 := no 78 79
def guard79 := ng 78 79
def mean79 := neg mean78

def raw80 := arrow 68 79 80
def guard80 := ig 68 79 80
def mean80 := imp mean68 mean79

def raw81 := every 23 80 81
def guard81 := ug 23 80 81
def mean81 := all 52 mean80

def raw82 := no 81 82
def guard82 := ng 81 82
def mean82 := neg mean81

def raw83 := atomic 20 21 83
def guard83 := ag 20 21 83
def mean83 := mem 50 51

def raw84 := arrow 83 61 84
def guard84 := ig 83 61 84
def mean84 := imp mean83 mean61

def raw85 := every 20 84 85
def guard85 := ug 20 84 85
def mean85 := all 50 mean84

def raw86 := no 85 86
def guard86 := ng 85 86
def mean86 := neg mean85

def raw87 := equal 21 23 87
def guard87 := eg 21 23 87
def mean87 := eq 51 52

def raw88 := arrow 66 87 88
def guard88 := ig 66 87 88
def mean88 := imp mean66 mean87

def raw89 := every 21 88 89
def guard89 := ug 21 88 89
def mean89 := all 51 mean88

def raw90 := no 89 90
def guard90 := ng 89 90
def mean90 := neg mean89

def raw91 := arrow 68 90 91
def guard91 := ig 68 90 91
def mean91 := imp mean68 mean90

def raw92 := no 91 92
def guard92 := ng 91 92
def mean92 := neg mean91

def raw93 := arrow 83 92 93
def guard93 := ig 83 92 93
def mean93 := imp mean83 mean92

def raw94 := every 20 93 94
def guard94 := ug 20 93 94
def mean94 := all 50 mean93

def raw95 := no 94 95
def guard95 := ng 94 95
def mean95 := neg mean94

def raw96 := arrow 86 95 96
def guard96 := ig 86 95 96
def mean96 := imp mean86 mean95

def raw97 := no 96 97
def guard97 := ng 96 97
def mean97 := neg mean96

def raw98 := no 97 98
def guard98 := ng 97 98
def mean98 := neg mean97

def raw99 := arrow 66 98 99
def guard99 := ig 66 98 99
def mean99 := imp mean66 mean98

def raw100 := every 21 99 100
def guard100 := ug 21 99 100
def mean100 := all 51 mean99

def raw101 := no 100 101
def guard101 := ng 100 101
def mean101 := neg mean100

def raw102 := no 101 102
def guard102 := ng 101 102
def mean102 := neg mean101

def raw103 := atomic 23 21 103
def guard103 := ag 23 21 103
def mean103 := mem 52 51

def raw104 := arrow 103 102 104
def guard104 := ig 103 102 104
def mean104 := imp mean103 mean102

def raw105 := every 23 104 105
def guard105 := ug 23 104 105
def mean105 := all 52 mean104

def raw106 := no 105 106
def guard106 := ng 105 106
def mean106 := neg mean105

def names := [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106]
def codes := (conj raw60 (conj raw61 (conj raw62 (conj raw63 (conj raw64 (conj raw65 (conj raw66 (conj raw67 (conj raw68 (conj raw69 (conj raw70 (conj raw71 (conj raw72 (conj raw73 (conj raw74 (conj raw75 (conj raw76 (conj raw77 (conj raw78 (conj raw79 (conj raw80 (conj raw81 (conj raw82 (conj raw83 (conj raw84 (conj raw85 (conj raw86 (conj raw87 (conj raw88 (conj raw89 (conj raw90 (conj raw91 (conj raw92 (conj raw93 (conj raw94 (conj raw95 (conj raw96 (conj raw97 (conj raw98 (conj raw99 (conj raw100 (conj raw101 (conj raw102 (conj raw103 (conj raw104 (conj raw105 raw106))))))))))))))))))))))))))))))))))))))))))))))
def guards := (conj guard60 (conj guard61 (conj guard62 (conj guard63 (conj guard64 (conj guard65 (conj guard66 (conj guard67 (conj guard68 (conj guard69 (conj guard70 (conj guard71 (conj guard72 (conj guard73 (conj guard74 (conj guard75 (conj guard76 (conj guard77 (conj guard78 (conj guard79 (conj guard80 (conj guard81 (conj guard82 (conj guard83 (conj guard84 (conj guard85 (conj guard86 (conj guard87 (conj guard88 (conj guard89 (conj guard90 (conj guard91 (conj guard92 (conj guard93 (conj guard94 (conj guard95 (conj guard96 (conj guard97 (conj guard98 (conj guard99 (conj guard100 (conj guard101 (conj guard102 (conj guard103 (conj guard104 (conj guard105 guard106))))))))))))))))))))))))))))))))))))))))))))))
def valid := conj (mem 82 7) (mem 106 7)
def eval (p : Formula) (c : Nat) := all 10 (all 50 (all 51 (all 52
  (imp (pack 10 50 51 52) (iff (query 8 c 10) p)))))
def state := conj Three.facts (conj (transitive 3)
  (conj (LimitCodes.clauses 3 8) (conj (DiagCodes.eqClauses 3 8) guards)))

example : mean82 = Geometry.DiagonalReading.semD := rfl
example : mean106 = Geometry.DiagonalReading.semE := rfl

end LTF.C.Hilbert.C2.DiagSyntax
