import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161340 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17217242610725289984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [12, 5]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
