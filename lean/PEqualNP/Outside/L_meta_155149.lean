import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155149 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (70932780505166064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [5, 3]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
