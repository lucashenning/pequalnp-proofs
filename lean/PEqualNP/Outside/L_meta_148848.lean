import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_148848 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859381406976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 3]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
