import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151601 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374963559453992960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 7]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
