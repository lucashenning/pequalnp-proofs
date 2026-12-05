import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_149386 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8102257202207719423 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel
