import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151905 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263505119477759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
