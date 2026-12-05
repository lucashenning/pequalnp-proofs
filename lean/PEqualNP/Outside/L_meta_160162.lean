import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160162 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263505977901184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
