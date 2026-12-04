import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140887 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446462603021516800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 4]⟩], 9⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
