import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155152 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17270160717821767595 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 0]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
