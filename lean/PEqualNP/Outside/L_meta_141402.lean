import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_141402 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17524617979692580863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [8, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
