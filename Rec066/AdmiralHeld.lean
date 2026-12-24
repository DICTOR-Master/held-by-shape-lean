module

public import Rec066.AdmiralPieces1
public import Rec066.AdmiralPieces2
public import Rec066.AdmiralPieces3
public import Rec066.AdmiralPieces4
public import Rec066.AdmiralPieces5
public import Rec066.AdmiralPieces6

@[expose] public section

/-! The contact data of the tested pieces are right, every face of a tested piece is on the surface of the layer
or carries a contact, and no locked piece can make a small rigid motion. Written by `gen_layer.py`. -/

namespace Rec066.Admiral

open DictoHeptahedraProof Rec066

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The contact corners of every tested piece are the corners of the polygons in which its parts meet the parts of
other bodies. -/
theorem admiral_contacts : ∀ p ∈ tested, ContactData layer p.1 p.2 := by
  rw [layer_eq]
  intro p hp
  simp only [tested, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (contactData_of_chk p012_chk).1
  · exact (contactData_of_chk p013_chk).1
  · exact (contactData_of_chk p014_chk).1
  · exact (contactData_of_chk p015_chk).1
  · exact (contactData_of_chk p018_chk).1
  · exact (contactData_of_chk p026_chk).1
  · exact (contactData_of_chk p029_chk).1
  · exact (contactData_of_chk p042_chk).1
  · exact (contactData_of_chk p043_chk).1
  · exact (contactData_of_chk p044_chk).1
  · exact (contactData_of_chk p045_chk).1
  · exact (contactData_of_chk p047_chk).1
  · exact (contactData_of_chk p050_chk).1
  · exact (contactData_of_chk p051_chk).1
  · exact (contactData_of_chk p052_chk).1
  · exact (contactData_of_chk p053_chk).1
  · exact (contactData_of_chk p054_chk).1
  · exact (contactData_of_chk p055_chk).1
  · exact (contactData_of_chk p056_chk).1
  · exact (contactData_of_chk p057_chk).1
  · exact (contactData_of_chk p058_chk).1
  · exact (contactData_of_chk p059_chk).1
  · exact (contactData_of_chk p060_chk).1
  · exact (contactData_of_chk p061_chk).1
  · exact (contactData_of_chk p062_chk).1
  · exact (contactData_of_chk p063_chk).1
  · exact (contactData_of_chk p064_chk).1
  · exact (contactData_of_chk p065_chk).1
  · exact (contactData_of_chk p069_chk).1
  · exact (contactData_of_chk p070_chk).1
  · exact (contactData_of_chk p071_chk).1
  · exact (contactData_of_chk p072_chk).1
  · exact (contactData_of_chk p073_chk).1
  · exact (contactData_of_chk p074_chk).1
  · exact (contactData_of_chk p075_chk).1
  · exact (contactData_of_chk p085_chk).1
  · exact (contactData_of_chk p091_chk).1
  · exact (contactData_of_chk p095_chk).1
  · exact (contactData_of_chk p099_chk).1
  · exact (contactData_of_chk p100_chk).1
  · exact (contactData_of_chk p101_chk).1
  · exact (contactData_of_chk p102_chk).1
  · exact (contactData_of_chk p103_chk).1
  · exact (contactData_of_chk p104_chk).1
  · exact (contactData_of_chk p105_chk).1
  · exact (contactData_of_chk p115_chk).1

/-- Every face of every tested piece is on the surface of the layer, or inside its own body, or carries a contact. -/
theorem admiral_interior : ∀ p ∈ tested, Surrounded layer u p.1 p.2 := by
  rw [layer_eq]
  intro p hp
  simp only [tested, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact surrounded_of_chk p012_sur
  · exact surrounded_of_chk p013_sur
  · exact surrounded_of_chk p014_sur
  · exact surrounded_of_chk p015_sur
  · exact surrounded_of_chk p018_sur
  · exact surrounded_of_chk p026_sur
  · exact surrounded_of_chk p029_sur
  · exact surrounded_of_chk p042_sur
  · exact surrounded_of_chk p043_sur
  · exact surrounded_of_chk p044_sur
  · exact surrounded_of_chk p045_sur
  · exact surrounded_of_chk p047_sur
  · exact surrounded_of_chk p050_sur
  · exact surrounded_of_chk p051_sur
  · exact surrounded_of_chk p052_sur
  · exact surrounded_of_chk p053_sur
  · exact surrounded_of_chk p054_sur
  · exact surrounded_of_chk p055_sur
  · exact surrounded_of_chk p056_sur
  · exact surrounded_of_chk p057_sur
  · exact surrounded_of_chk p058_sur
  · exact surrounded_of_chk p059_sur
  · exact surrounded_of_chk p060_sur
  · exact surrounded_of_chk p061_sur
  · exact surrounded_of_chk p062_sur
  · exact surrounded_of_chk p063_sur
  · exact surrounded_of_chk p064_sur
  · exact surrounded_of_chk p065_sur
  · exact surrounded_of_chk p069_sur
  · exact surrounded_of_chk p070_sur
  · exact surrounded_of_chk p071_sur
  · exact surrounded_of_chk p072_sur
  · exact surrounded_of_chk p073_sur
  · exact surrounded_of_chk p074_sur
  · exact surrounded_of_chk p075_sur
  · exact surrounded_of_chk p085_sur
  · exact surrounded_of_chk p091_sur
  · exact surrounded_of_chk p095_sur
  · exact surrounded_of_chk p099_sur
  · exact surrounded_of_chk p100_sur
  · exact surrounded_of_chk p101_sur
  · exact surrounded_of_chk p102_sur
  · exact surrounded_of_chk p103_sur
  · exact surrounded_of_chk p104_sur
  · exact surrounded_of_chk p105_sur
  · exact surrounded_of_chk p115_sur

/-- No locked piece can make a small rigid motion, the other bodies fixed. -/
theorem admiral_held : ∀ i ∈ [13, 14, 15, 18, 26, 29, 43, 44, 45, 47, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62,
    63, 64, 65, 69, 70, 71, 72, 73, 74, 75, 85, 91, 95, 99, 100, 101, 102, 103, 104, 105, 115], HeldIn layer i := by
  rw [layer_eq]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact heldIn_of_chk p013_chk (by decide) p013_locked
  · exact heldIn_of_chk p014_chk (by decide) p014_locked
  · exact heldIn_of_chk p015_chk (by decide) p015_locked
  · exact heldIn_of_chk p018_chk (by decide) p018_locked
  · exact heldIn_of_chk p026_chk (by decide) p026_locked
  · exact heldIn_of_chk p029_chk (by decide) p029_locked
  · exact heldIn_of_chk p043_chk (by decide) p043_locked
  · exact heldIn_of_chk p044_chk (by decide) p044_locked
  · exact heldIn_of_chk p045_chk (by decide) p045_locked
  · exact heldIn_of_chk p047_chk (by decide) p047_locked
  · exact heldIn_of_chk p051_chk (by decide) p051_locked
  · exact heldIn_of_chk p052_chk (by decide) p052_locked
  · exact heldIn_of_chk p053_chk (by decide) p053_locked
  · exact heldIn_of_chk p054_chk (by decide) p054_locked
  · exact heldIn_of_chk p055_chk (by decide) p055_locked
  · exact heldIn_of_chk p056_chk (by decide) p056_locked
  · exact heldIn_of_chk p058_chk (by decide) p058_locked
  · exact heldIn_of_chk p059_chk (by decide) p059_locked
  · exact heldIn_of_chk p060_chk (by decide) p060_locked
  · exact heldIn_of_chk p061_chk (by decide) p061_locked
  · exact heldIn_of_chk p062_chk (by decide) p062_locked
  · exact heldIn_of_chk p063_chk (by decide) p063_locked
  · exact heldIn_of_chk p064_chk (by decide) p064_locked
  · exact heldIn_of_chk p065_chk (by decide) p065_locked
  · exact heldIn_of_chk p069_chk (by decide) p069_locked
  · exact heldIn_of_chk p070_chk (by decide) p070_locked
  · exact heldIn_of_chk p071_chk (by decide) p071_locked
  · exact heldIn_of_chk p072_chk (by decide) p072_locked
  · exact heldIn_of_chk p073_chk (by decide) p073_locked
  · exact heldIn_of_chk p074_chk (by decide) p074_locked
  · exact heldIn_of_chk p075_chk (by decide) p075_locked
  · exact heldIn_of_chk p085_chk (by decide) p085_locked
  · exact heldIn_of_chk p091_chk (by decide) p091_locked
  · exact heldIn_of_chk p095_chk (by decide) p095_locked
  · exact heldIn_of_chk p099_chk (by decide) p099_locked
  · exact heldIn_of_chk p100_chk (by decide) p100_locked
  · exact heldIn_of_chk p101_chk (by decide) p101_locked
  · exact heldIn_of_chk p102_chk (by decide) p102_locked
  · exact heldIn_of_chk p103_chk (by decide) p103_locked
  · exact heldIn_of_chk p104_chk (by decide) p104_locked
  · exact heldIn_of_chk p105_chk (by decide) p105_locked
  · exact heldIn_of_chk p115_chk (by decide) p115_locked

/-- The base of every free piece lies on the surface of the layer. -/
theorem face_pyramids_base : ∀ p ∈ ([(12, base_p012), (42, base_p042), (50, base_p050), (57, base_p057)] : List (ℕ ×
    Face)), OnSurface layer u p.1 p.2 := by
  rw [layer_eq]
  exact onSurface_of_chk (by decide +kernel)

end Rec066.Admiral
