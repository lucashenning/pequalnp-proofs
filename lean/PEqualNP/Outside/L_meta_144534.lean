import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144534 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72340173073878799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
