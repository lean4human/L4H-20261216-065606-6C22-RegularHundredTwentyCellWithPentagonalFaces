import Target
import CountFaces

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨Cell120.vertices, Cell120.vertex_dim, Cell120.regular_vertices,
    Cell120.facet_count, ?_, ?_⟩
  · exact fun _ h => Cell120.ridge_vertices h
  · exact fun _ h => Cell120.facet_ridges h
