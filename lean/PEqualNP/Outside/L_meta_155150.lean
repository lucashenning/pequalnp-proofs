import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155150 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13763210470817311232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 3]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
