module

public import Rec066.AdmiralHeld
public import Rec066.AdmiralMorePieces1
public import Rec066.AdmiralMorePieces2
public import Rec066.AdmiralMorePieces3
public import Rec066.AdmiralMorePieces4

@[expose] public section

/-! Every icosahedron of the layer is locked and held; every Admiral Cap is surrounded, locked and held, or has a face that
is not surrounded (the rim of the layer). Written by `gen_more.py`. -/

namespace Rec066.Admiral

open DictoHeptahedraProof Rec066

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The icosahedra of the layer. -/
def icos : List ℕ := [28, 35, 58, 69, 88, 99, 110, 117]

/-- The surrounded Admiral Caps of the layer. -/
def capsIn : List ℕ :=
  [29, 34, 39, 59, 60, 61, 62, 63, 64, 70, 71, 72, 73, 74, 75, 91, 94, 100, 101, 102, 103, 104, 105, 115, 119]

/-- The Admiral Caps on the rim of the layer. -/
def capsRim : List ℕ :=
  [30, 31, 32, 33, 36, 37, 38, 40, 41, 89, 90, 92, 93, 111, 112, 113, 114, 116, 118, 120, 121, 122, 123]

/-- The bodies of two parts (the Admiral Caps) are those of `capsIn` and `capsRim`, the bodies of one part with 12
corners (the icosahedra) those of `icos`. -/
theorem kinds_listed : layer.length = 124 ∧ ∀ i < 124, ((layer.getD i []).length = 2 ↔ i ∈ capsIn ++ capsRim) ∧
    ((layer.getD i []).map List.length = [12] ↔ i ∈ icos) := by
  rw [layer_eq]; decide +kernel

/-- Every icosahedron of the layer is locked on its contact corners and held. -/
theorem icosahedra_all_locked : ∀ i ∈ icos, (∃ c cs, ContactData layer i cs ∧ Locked c cs) ∧ HeldIn layer i := by
  rw [layer_eq]
  intro i hi
  simp only [icos, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨c_p028, cs_p028, (contactData_of_chk p028_chk).1, p028_locked⟩,
      heldIn_of_chk p028_chk (by decide) p028_locked⟩
  · exact ⟨⟨c_p035, cs_p035, (contactData_of_chk p035_chk).1, p035_locked⟩,
      heldIn_of_chk p035_chk (by decide) p035_locked⟩
  · exact ⟨⟨c_p058, cs_p058, (contactData_of_chk p058_chk).1, p058_locked⟩,
      heldIn_of_chk p058_chk (by decide) p058_locked⟩
  · exact ⟨⟨c_p069, cs_p069, (contactData_of_chk p069_chk).1, p069_locked⟩,
      heldIn_of_chk p069_chk (by decide) p069_locked⟩
  · exact ⟨⟨c_p088, cs_p088, (contactData_of_chk p088_chk).1, p088_locked⟩,
      heldIn_of_chk p088_chk (by decide) p088_locked⟩
  · exact ⟨⟨c_p099, cs_p099, (contactData_of_chk p099_chk).1, p099_locked⟩,
      heldIn_of_chk p099_chk (by decide) p099_locked⟩
  · exact ⟨⟨c_p110, cs_p110, (contactData_of_chk p110_chk).1, p110_locked⟩,
      heldIn_of_chk p110_chk (by decide) p110_locked⟩
  · exact ⟨⟨c_p117, cs_p117, (contactData_of_chk p117_chk).1, p117_locked⟩,
      heldIn_of_chk p117_chk (by decide) p117_locked⟩

/-- Every surrounded Admiral Cap is locked on its contact corners and held. -/
theorem interior_caps_locked : ∀ i ∈ capsIn,
    (∃ c cs, ContactData layer i cs ∧ Surrounded layer u i cs ∧ Locked c cs) ∧ HeldIn layer i := by
  rw [layer_eq]
  intro i hi
  simp only [capsIn, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨c_p029, cs_p029, (contactData_of_chk p029_chk).1, surrounded_of_chk p029_sur, p029_locked⟩,
      heldIn_of_chk p029_chk (by decide) p029_locked⟩
  · exact ⟨⟨c_p034, cs_p034, (contactData_of_chk p034_chk).1, surrounded_of_chk p034_sur, p034_locked⟩,
      heldIn_of_chk p034_chk (by decide) p034_locked⟩
  · exact ⟨⟨c_p039, cs_p039, (contactData_of_chk p039_chk).1, surrounded_of_chk p039_sur, p039_locked⟩,
      heldIn_of_chk p039_chk (by decide) p039_locked⟩
  · exact ⟨⟨c_p059, cs_p059, (contactData_of_chk p059_chk).1, surrounded_of_chk p059_sur, p059_locked⟩,
      heldIn_of_chk p059_chk (by decide) p059_locked⟩
  · exact ⟨⟨c_p060, cs_p060, (contactData_of_chk p060_chk).1, surrounded_of_chk p060_sur, p060_locked⟩,
      heldIn_of_chk p060_chk (by decide) p060_locked⟩
  · exact ⟨⟨c_p061, cs_p061, (contactData_of_chk p061_chk).1, surrounded_of_chk p061_sur, p061_locked⟩,
      heldIn_of_chk p061_chk (by decide) p061_locked⟩
  · exact ⟨⟨c_p062, cs_p062, (contactData_of_chk p062_chk).1, surrounded_of_chk p062_sur, p062_locked⟩,
      heldIn_of_chk p062_chk (by decide) p062_locked⟩
  · exact ⟨⟨c_p063, cs_p063, (contactData_of_chk p063_chk).1, surrounded_of_chk p063_sur, p063_locked⟩,
      heldIn_of_chk p063_chk (by decide) p063_locked⟩
  · exact ⟨⟨c_p064, cs_p064, (contactData_of_chk p064_chk).1, surrounded_of_chk p064_sur, p064_locked⟩,
      heldIn_of_chk p064_chk (by decide) p064_locked⟩
  · exact ⟨⟨c_p070, cs_p070, (contactData_of_chk p070_chk).1, surrounded_of_chk p070_sur, p070_locked⟩,
      heldIn_of_chk p070_chk (by decide) p070_locked⟩
  · exact ⟨⟨c_p071, cs_p071, (contactData_of_chk p071_chk).1, surrounded_of_chk p071_sur, p071_locked⟩,
      heldIn_of_chk p071_chk (by decide) p071_locked⟩
  · exact ⟨⟨c_p072, cs_p072, (contactData_of_chk p072_chk).1, surrounded_of_chk p072_sur, p072_locked⟩,
      heldIn_of_chk p072_chk (by decide) p072_locked⟩
  · exact ⟨⟨c_p073, cs_p073, (contactData_of_chk p073_chk).1, surrounded_of_chk p073_sur, p073_locked⟩,
      heldIn_of_chk p073_chk (by decide) p073_locked⟩
  · exact ⟨⟨c_p074, cs_p074, (contactData_of_chk p074_chk).1, surrounded_of_chk p074_sur, p074_locked⟩,
      heldIn_of_chk p074_chk (by decide) p074_locked⟩
  · exact ⟨⟨c_p075, cs_p075, (contactData_of_chk p075_chk).1, surrounded_of_chk p075_sur, p075_locked⟩,
      heldIn_of_chk p075_chk (by decide) p075_locked⟩
  · exact ⟨⟨c_p091, cs_p091, (contactData_of_chk p091_chk).1, surrounded_of_chk p091_sur, p091_locked⟩,
      heldIn_of_chk p091_chk (by decide) p091_locked⟩
  · exact ⟨⟨c_p094, cs_p094, (contactData_of_chk p094_chk).1, surrounded_of_chk p094_sur, p094_locked⟩,
      heldIn_of_chk p094_chk (by decide) p094_locked⟩
  · exact ⟨⟨c_p100, cs_p100, (contactData_of_chk p100_chk).1, surrounded_of_chk p100_sur, p100_locked⟩,
      heldIn_of_chk p100_chk (by decide) p100_locked⟩
  · exact ⟨⟨c_p101, cs_p101, (contactData_of_chk p101_chk).1, surrounded_of_chk p101_sur, p101_locked⟩,
      heldIn_of_chk p101_chk (by decide) p101_locked⟩
  · exact ⟨⟨c_p102, cs_p102, (contactData_of_chk p102_chk).1, surrounded_of_chk p102_sur, p102_locked⟩,
      heldIn_of_chk p102_chk (by decide) p102_locked⟩
  · exact ⟨⟨c_p103, cs_p103, (contactData_of_chk p103_chk).1, surrounded_of_chk p103_sur, p103_locked⟩,
      heldIn_of_chk p103_chk (by decide) p103_locked⟩
  · exact ⟨⟨c_p104, cs_p104, (contactData_of_chk p104_chk).1, surrounded_of_chk p104_sur, p104_locked⟩,
      heldIn_of_chk p104_chk (by decide) p104_locked⟩
  · exact ⟨⟨c_p105, cs_p105, (contactData_of_chk p105_chk).1, surrounded_of_chk p105_sur, p105_locked⟩,
      heldIn_of_chk p105_chk (by decide) p105_locked⟩
  · exact ⟨⟨c_p115, cs_p115, (contactData_of_chk p115_chk).1, surrounded_of_chk p115_sur, p115_locked⟩,
      heldIn_of_chk p115_chk (by decide) p115_locked⟩
  · exact ⟨⟨c_p119, cs_p119, (contactData_of_chk p119_chk).1, surrounded_of_chk p119_sur, p119_locked⟩,
      heldIn_of_chk p119_chk (by decide) p119_locked⟩

/-- Every other Admiral Cap has a face that is not surrounded (the rim of the layer). -/
theorem rim_caps : ∀ i ∈ capsRim, ∃ cs, ContactData layer i cs ∧ ¬ Surrounded layer u i cs := by
  rw [layer_eq]
  intro i hi
  simp only [capsRim, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨cs_p030, (contactData_of_chk p030_chk).1, not_surrounded_of_chk p030_nsur⟩
  · exact ⟨cs_p031, (contactData_of_chk p031_chk).1, not_surrounded_of_chk p031_nsur⟩
  · exact ⟨cs_p032, (contactData_of_chk p032_chk).1, not_surrounded_of_chk p032_nsur⟩
  · exact ⟨cs_p033, (contactData_of_chk p033_chk).1, not_surrounded_of_chk p033_nsur⟩
  · exact ⟨cs_p036, (contactData_of_chk p036_chk).1, not_surrounded_of_chk p036_nsur⟩
  · exact ⟨cs_p037, (contactData_of_chk p037_chk).1, not_surrounded_of_chk p037_nsur⟩
  · exact ⟨cs_p038, (contactData_of_chk p038_chk).1, not_surrounded_of_chk p038_nsur⟩
  · exact ⟨cs_p040, (contactData_of_chk p040_chk).1, not_surrounded_of_chk p040_nsur⟩
  · exact ⟨cs_p041, (contactData_of_chk p041_chk).1, not_surrounded_of_chk p041_nsur⟩
  · exact ⟨cs_p089, (contactData_of_chk p089_chk).1, not_surrounded_of_chk p089_nsur⟩
  · exact ⟨cs_p090, (contactData_of_chk p090_chk).1, not_surrounded_of_chk p090_nsur⟩
  · exact ⟨cs_p092, (contactData_of_chk p092_chk).1, not_surrounded_of_chk p092_nsur⟩
  · exact ⟨cs_p093, (contactData_of_chk p093_chk).1, not_surrounded_of_chk p093_nsur⟩
  · exact ⟨cs_p111, (contactData_of_chk p111_chk).1, not_surrounded_of_chk p111_nsur⟩
  · exact ⟨cs_p112, (contactData_of_chk p112_chk).1, not_surrounded_of_chk p112_nsur⟩
  · exact ⟨cs_p113, (contactData_of_chk p113_chk).1, not_surrounded_of_chk p113_nsur⟩
  · exact ⟨cs_p114, (contactData_of_chk p114_chk).1, not_surrounded_of_chk p114_nsur⟩
  · exact ⟨cs_p116, (contactData_of_chk p116_chk).1, not_surrounded_of_chk p116_nsur⟩
  · exact ⟨cs_p118, (contactData_of_chk p118_chk).1, not_surrounded_of_chk p118_nsur⟩
  · exact ⟨cs_p120, (contactData_of_chk p120_chk).1, not_surrounded_of_chk p120_nsur⟩
  · exact ⟨cs_p121, (contactData_of_chk p121_chk).1, not_surrounded_of_chk p121_nsur⟩
  · exact ⟨cs_p122, (contactData_of_chk p122_chk).1, not_surrounded_of_chk p122_nsur⟩
  · exact ⟨cs_p123, (contactData_of_chk p123_chk).1, not_surrounded_of_chk p123_nsur⟩

end Rec066.Admiral
