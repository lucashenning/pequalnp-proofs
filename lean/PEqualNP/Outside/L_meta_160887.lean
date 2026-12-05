import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160887 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073620029440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
