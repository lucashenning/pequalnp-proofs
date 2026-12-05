import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155146 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72056494526365440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
