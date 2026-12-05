import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155148 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600442459326600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
