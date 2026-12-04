import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143639 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355429974016048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
