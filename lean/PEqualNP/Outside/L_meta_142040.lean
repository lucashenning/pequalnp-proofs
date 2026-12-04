import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_142040 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4899991161369788416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 7]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
