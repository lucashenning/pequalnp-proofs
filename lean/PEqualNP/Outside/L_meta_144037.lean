import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_144037 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (289360691284934656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 7]⟩, ⟨.and, [8, 5]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
