import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149482 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608443184335770999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
