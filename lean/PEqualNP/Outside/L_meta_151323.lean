import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151323 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446650250148752040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 6]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
