import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_16701 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1962173060915899008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  refine ⟨⟨[⟨.not, [1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [13, 5]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 12]⟩], 16⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
