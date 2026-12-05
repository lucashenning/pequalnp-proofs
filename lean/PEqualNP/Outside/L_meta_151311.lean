import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151311 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723342345328783857 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [5, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 2]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
