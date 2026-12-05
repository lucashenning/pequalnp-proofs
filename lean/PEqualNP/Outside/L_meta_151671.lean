import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151671 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691230942208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 11]⟩, ⟨.and, [12, 10]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
