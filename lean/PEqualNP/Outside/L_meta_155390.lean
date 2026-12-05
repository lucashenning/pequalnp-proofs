import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155390 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (57421479373439112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [0, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [6, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
