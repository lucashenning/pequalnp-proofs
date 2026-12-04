import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139775 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073423211724 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [7, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
