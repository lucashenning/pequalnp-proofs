import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164078 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2868882090 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 7]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
