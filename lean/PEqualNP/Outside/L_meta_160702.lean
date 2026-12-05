import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160702 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148913573113364479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
