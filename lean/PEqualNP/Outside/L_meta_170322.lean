import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170322 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750699544823039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 7]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
