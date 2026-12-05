import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166233 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17195493978370386602 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 8]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
