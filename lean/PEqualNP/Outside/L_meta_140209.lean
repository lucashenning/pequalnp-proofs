import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_140209 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365880162083667967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [3, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
