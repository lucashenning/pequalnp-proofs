import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140201 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102596597743375 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.not, [2]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
