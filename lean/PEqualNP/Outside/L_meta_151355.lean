import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151355 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1084241610541105152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
