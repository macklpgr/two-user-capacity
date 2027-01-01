import AverageApproximation

/-! Small executable checks. The strict comparison rejects equality. -/
namespace ZCorner.AverageExamples

def clear : Channel where
  A := Fin 3
  B := Fin 2
  X := Fin 3
  Y := Fin 2
  f := id
  g := fun _ b => b

#guard clear.avgSearch 1 3 2 1 2
#guard !(clear.avgSearch 1 2 2 0 1)
#guard !(clear.avgSearch 1 0 2 0 1)
#guard clear.avgLower 0 == 0

end ZCorner.AverageExamples
