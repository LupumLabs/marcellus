#[path = "fuel_guest.rs"]
mod guest;

fn main() {
    for scenario in 0..10 {
        for seed in 0..32 {
            println!("{scenario} {seed} {}", guest::film_probe(scenario, seed));
        }
    }
}
