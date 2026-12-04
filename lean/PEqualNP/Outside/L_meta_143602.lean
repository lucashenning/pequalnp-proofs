import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143602 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225176549903564 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [3, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 1]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
