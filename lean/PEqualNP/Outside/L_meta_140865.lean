import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140865 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872305381551330645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 6]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
