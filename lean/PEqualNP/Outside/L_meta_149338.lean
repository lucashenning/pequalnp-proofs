import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149338 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782941110614971 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
