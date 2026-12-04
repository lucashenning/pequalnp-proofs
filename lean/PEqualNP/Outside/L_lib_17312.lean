import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17312 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574976837702676480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [15, 3]⟩, ⟨.and, [14, 16]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
