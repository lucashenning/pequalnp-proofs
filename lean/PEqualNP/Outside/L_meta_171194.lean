import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171194 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187647121164810 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
