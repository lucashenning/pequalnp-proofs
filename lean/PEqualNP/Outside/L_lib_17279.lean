import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_17279 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (56512428057871808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [14, 5]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 13]⟩], 17⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
