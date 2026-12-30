use super::*;

pub(super) fn write_active_rank(dir: &Path, recipe_hash: &str) -> PathBuf {
    write_active_rank_with_recipe(dir, recipe_hash)
}

pub(super) fn write_active_rank_with_recipe(dir: &Path, recipe_hash: &str) -> PathBuf {
    let path = dir.join("active-rank.json");
    fs::write(
        &path,
        format!(
            r#"{{
  "checkpoint": {{
    "run_id": "fixture",
    "step": 1,
    "recipe_hash": "{recipe_hash}"
  }},
  "observation_count": 4,
  "latent_dim": 2,
  "energy_fraction": 0.99,
  "active_rank": 1,
  "mean": [0.0, 0.0],
  "singular_values": [1.0, 0.0],
  "explained_variance": [1.0, 0.0],
  "cumulative_explained_variance": [1.0, 1.0],
  "components": [[1.0, 0.0], [0.0, 1.0]],
  "mean_kl": [1.0, 0.0],
  "kl_rank_order": [0, 1]
}}"#
        ),
    )
    .unwrap();
    path
}
