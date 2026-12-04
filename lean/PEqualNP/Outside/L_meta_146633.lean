import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146633 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446181115166195711 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.or, [12, 2]⟩], 13⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
