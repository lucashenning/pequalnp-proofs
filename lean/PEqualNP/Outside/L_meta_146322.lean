import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146322 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216212548200990856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
