import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150967 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463332920197290 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [11, 7]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
