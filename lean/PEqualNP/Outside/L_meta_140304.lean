import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140304 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281474976776192 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
