import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155358 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187647121205920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
