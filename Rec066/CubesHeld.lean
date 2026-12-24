module

public import Rec066.CubesPieces1

@[expose] public section

/-! The contact data of the tested pieces are right, every face of a tested piece is on the surface of the layer
or carries a contact, and no locked piece can make a small rigid motion. Written by `gen_layer.py`. -/

namespace Rec066.Cubes

open DictoHeptahedraProof Rec066

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The contact corners of every tested piece are the corners of the polygons in which its parts meet the parts of
other bodies. -/
theorem cubes_contacts : ∀ p ∈ tested, ContactData layer p.1 p.2 := by
  rw [layer_eq]
  intro p hp
  simp only [tested, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (contactData_of_chk p009_chk).1
  · exact (contactData_of_chk p010_chk).1
  · exact (contactData_of_chk p015_chk).1
  · exact (contactData_of_chk p016_chk).1
  · exact (contactData_of_chk p017_chk).1
  · exact (contactData_of_chk p018_chk).1
  · exact (contactData_of_chk p022_chk).1
  · exact (contactData_of_chk p023_chk).1
  · exact (contactData_of_chk p024_chk).1
  · exact (contactData_of_chk p025_chk).1
  · exact (contactData_of_chk p030_chk).1
  · exact (contactData_of_chk p031_chk).1

/-- Every face of every tested piece is on the surface of the layer, or inside its own body, or carries a contact. -/
theorem cubes_interior : ∀ p ∈ tested, Surrounded layer u p.1 p.2 := by
  rw [layer_eq]
  intro p hp
  simp only [tested, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact surrounded_of_chk p009_sur
  · exact surrounded_of_chk p010_sur
  · exact surrounded_of_chk p015_sur
  · exact surrounded_of_chk p016_sur
  · exact surrounded_of_chk p017_sur
  · exact surrounded_of_chk p018_sur
  · exact surrounded_of_chk p022_sur
  · exact surrounded_of_chk p023_sur
  · exact surrounded_of_chk p024_sur
  · exact surrounded_of_chk p025_sur
  · exact surrounded_of_chk p030_sur
  · exact surrounded_of_chk p031_sur

/-- The base of every free piece lies on the surface of the layer. -/
theorem cubes_base : ∀ p ∈ ([(9, bottom faces_p009), (10, bottom faces_p010), (15, bottom faces_p015), (16, bottom
    faces_p016), (17, bottom faces_p017), (18, bottom faces_p018), (22, bottom faces_p022), (23, bottom faces_p023),
    (24, bottom faces_p024), (25, bottom faces_p025), (30, bottom faces_p030), (31, bottom faces_p031)] : List (ℕ ×
    Face)), OnSurface layer u p.1 p.2 := by
  rw [layer_eq]
  exact onSurface_of_chk (by decide +kernel)

end Rec066.Cubes
