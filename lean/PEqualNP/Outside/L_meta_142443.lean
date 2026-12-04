import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142443 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639212082997930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 6]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
